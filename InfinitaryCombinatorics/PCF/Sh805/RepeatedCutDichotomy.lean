import InfinitaryCombinatorics.PCF.Sh805.ClubDefectSquare

/-!
# Preselecting only the labels forced by the first dominant trace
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}

/-- One name per cut suffices: the maximum at a given defective
cut is unique even though its tail laws need not be. -/
theorem DominantTrace.label_list (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    ∃ b : Point δ → Cardinal.{u}, (∀ j, Possible (rowArray k) (b j)) ∧
      ∀ j W ν, CutLaw R j W → TerminalDefect k μ W ν → b j = ν := by
  have he (j) : ∃ γ, Possible (rowArray k) γ ∧
      ∀ W ν, CutLaw R j W → TerminalDefect k μ W ν → γ = ν := by
    by_cases hz : ∃ W ν, CutLaw R j W ∧ TerminalDefect k μ W ν
    · obtain ⟨W,ν,hw,hd⟩ := hz
      exact ⟨ν,terminal_tcf_possible hk hp hw.ultra hd.value,fun Z ρ hZ he =>
        (h j W ν hw hd).2.1.unique (h j Z ρ hZ he).2.1⟩
    exact ⟨_,terminal_tcf_possible (k := k) hk hp (Ideal.excludePoint_isUltrafilterDual j)
      (principal_tcf (a := horizontalRow k 0) (fun t => rowArray_regular hk (t,0)) j),
      fun W ν hw hd => (hz ⟨W,ν,hw,hd⟩).elim⟩
  choose b hb hb' using he
  exact ⟨b,hb,hb'⟩

end InfinitaryCombinatorics.PCF

/-!
# A second generator system which tests all first-pass defect labels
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
def TestsDefects (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) : Prop :=
  ∀ i W ν, CutLaw R i W → TerminalDefect k μ W ν →
    ∀ γ, OnSupport (rowArray k) (G γ) ν → G ν ⊆ G γ

theorem DominantTrace.marked_system (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    ∃ G, JechSystem (rowArray k) G ∧ TestsDefects k μ G R := by
  obtain ⟨b,hb,hl⟩ := h.label_list hk hp
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  obtain ⟨G,hG,ht⟩ := jech_tests_small (rowArray_regular hk)
    (rowArray_progressive hk hp) hp' hb
  refine ⟨G,hG,?_⟩
  intro j W ν hw hd γ
  rw [← hl j W ν hw hd]
  exact ht γ j

/-- At an actual terminal coordinate no selection of inner labels is needed. -/
theorem JechSystem.tests_terminal (hG : JechSystem (rowArray k) G)
    (hl : τ ∈ range (horizontalRow k 0)) (γ)
    (hon : OnSupport (rowArray k) (G γ) τ) : G τ ⊆ G γ := by
  obtain ⟨j,rfl⟩ := hl
  exact hG.transitive γ (j,0) ((hG.closed γ).subset hon)

end InfinitaryCombinatorics.PCF

/-!
# Active prefix sites and their coherent true-cofinality readings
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- Both directions are essential: the generator contains the full
ambient terminal prefix, and a hit of this value implies inclusion
of its whole generator. -/
structure PrefixRelay (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop where
  cut : CutLaw Q i U
  below : τ < μ
  value : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)
  cover : ∀ l ∈ E, l < i → (l,0) ∈ G τ
  test : ∀ γ, OnSupport (rowArray k) (G γ) τ → G τ ⊆ G γ

def relaySites (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ)) : Set (Point δ) :=
  {i | ∃ U τ, PrefixRelay k μ G E Q i U τ}

theorem PrefixRelay.top (h : PrefixRelay k μ G E Q i U τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E) : PrefixTop k E i τ :=
  (h.cut.enlarge hs).prefix_top hk hp hG h.value h.cover

theorem TestsDefects.relay (h : TestsDefects k μ G R) (hq : Q ⊆ R)
    (hd : DominantTrace k μ G E Q) (hc : CutLaw Q i U) (ht : TerminalDefect k μ U τ) :
    PrefixRelay k μ G E Q i U τ :=
  ⟨hc,ht.below,ht.value,(hd i U τ hc ht).1,h i U τ (hc.enlarge hq) ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Choose simultaneous witnesses on all active prefixes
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
structure RelayTable (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ))
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop where
  ultra : ∀ j, (V j).IsUltrafilterDual
  value : ∀ j, HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length (b j))
  active : ∀ j ∈ relaySites k μ G E Q, PrefixRelay k μ G E Q j (V j) (b j)

theorem exists_relay_table (hk : ∀ j, ℵ₀ ≤ k j) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ)) :
    ∃ V b, RelayTable k μ G E Q V b := by
  have hw (j) : ∃ W : Ideal (Point δ), ∃ τ, W.IsUltrafilterDual ∧
      HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
      (j ∈ relaySites k μ G E Q → PrefixRelay k μ G E Q j W τ) := by
    by_cases hx : j ∈ relaySites k μ G E Q
    · obtain ⟨W,τ,hτ⟩ := hx
      exact ⟨W,τ,hτ.cut.ultra,hτ.value,fun _ => hτ⟩
    exact ⟨Ideal.excludePoint j,_,Ideal.excludePoint_isUltrafilterDual _,
      principal_tcf (a := horizontalRow k 0) (fun t => rowArray_regular hk (t,0)) j,
      fun h => (hx h).elim⟩
  choose V b hV hb ha using hw
  exact ⟨V,b,hV,hb,ha⟩

theorem RelayTable.progressive (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (j) :
    (b j).IsRegular ∧ #(Point δ) < b j := by
  have hb := terminal_tcf_possible hk hp (h.ultra j) (h.value j)
  obtain ⟨⟨t,_|n⟩,ht⟩ := hb.lower (rowArray_regular hk)
  · exact ⟨hb.1,((hp t).trans ((lt_omegaStep _).trans (Order.lt_succ _))).trans_le ht⟩
  exact ⟨hb.1,((hp t).trans (lt_finStep_succ _ n)).trans_le ht⟩

theorem RelayTable.join (h : RelayTable k μ G E Q V b)
    (hc : CutLaw (relaySites k μ G E Q) i U) :
    CutLaw Q i (U.fubini V) := by
  refine ⟨hc.ultra.fubini _ h.ultra,?_,?_⟩
  · exact U.eventually_mono hc.sites fun j hj =>
      (V j).eventually_mono (h.active j hj.1).cut.sites
        fun t ht => ⟨ht.1,(show t < j from ht.2).trans (show j < i from hj.2)⟩
  intro t ht
  exact U.eventually_mono (U.eventually_and hc.sites (hc.finalSeg t ht)) fun j hj =>
    (h.active j hj.1.1).cut.finalSeg t hj.2

end InfinitaryCombinatorics.PCF

/-!
# Every tail law on the active labels recovers a full prefix maximum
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem RelayTable.recover (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G)
    (hc : CutLaw (relaySites k μ G E Q) i U)
    (ht : HasTrueCofinality (frame b U) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length τ) ∧
      ∀ l ∈ E, l < i → (l,0) ∈ G τ := by
  have he := fubini_tcf (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) (fun j => (hp j).trans (base_lt_horizontalRow k 0 j))
    V h.ultra h.value hc.ultra ht
  have ha := terminal_generator_large hk hp hG (h.join hc).ultra he
  have hx := (Ideal.fubini_eventually_iff U V _).mp ha
  refine ⟨he,?_⟩
  intro l hl hli
  by_contra hn
  apply hc.ultra.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (U.eventually_and hc.sites hx) (hc.finalSeg l hli))
  intro j hj
  have hj' := h.active j hj.1.1.1
  have hon := terminal_tcf_support (A₀ := G τ) hk hp (h.ultra j) (h.value j) hj.1.2
  exact hn (hj'.test τ hon (hj'.cover l hl hj.2))

theorem RelayTable.maximum (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hc : CutLaw (relaySites k μ G E Q) i U)
    (ht : HasTrueCofinality (frame b U) (length τ)) :
    PrefixTop k E i τ := by
  obtain ⟨he,hl⟩ := h.recover hk hp hG hc ht
  exact ((h.join hc).enlarge hs).prefix_top hk hp hG he hl

end InfinitaryCombinatorics.PCF

/-!
# Exact bounded-ideal products on every cofinal earlier subfamily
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}

theorem RelayTable.every_tail (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hi : i ∈ relaySites k μ G E Q)
    (hc : CutLaw (relaySites k μ G E Q) i U) :
    HasTrueCofinality (frame b U) (length (b i)) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (fun j => (h.progressive hk hp j).1) hc.ultra
  have he := (h.maximum hk hp hG hs hc ht).unique ((h.active i hi).top hk hp hG hs)
  exact he ▸ ht

/-- The ideal is the actual bounded cut, not one selected ultrafilter.
The earlier cofinal subfamily can also be prescribed afterwards. -/
theorem RelayTable.bounded (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hi : i ∈ relaySites k μ G E Q)
    (hS : S ⊆ relaySites k μ G E Q) (hl : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hl.1)) (length (b i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => (h.progressive hk hp j).1)
    (fun j => (h.progressive hk hp j).2) (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact h.every_tail hk hp hG hs hi ((cutWindow.law hZ hz Subset.rfl).1.enlarge hS)

end InfinitaryCombinatorics.PCF

/-!
# Closing active sites at all limit cuts, including named terminal readings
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem RelayTable.limit_mem (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hR : Q ⊆ R) (htest : TestsDefects k μ G R)
    (hco : IsCofinal (relaySites k μ G E Q))
    (hi : i ∈ StrictLimitPoints (relaySites k μ G E Q)) :
    i ∈ relaySites k μ G E Q := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hi
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (fun j => (h.progressive hk hp j).1) hW.ultra
  obtain ⟨he,hl⟩ := h.recover hk hp hG hW ht
  have hcut := h.join hW
  obtain ⟨j,hj,hij⟩ := hco i
  have hj' := h.active j hj
  have hb : τ < μ := by
    have hs' := (hcut.enlarge hs).on_prefix he
    exact ((hj'.top hk hp hG hs).2 _ (hs'.mono
      (fun _ hl => ⟨hl.1,lt_of_lt_of_le hl.2 hij⟩))).trans_lt hj'.below
  refine ⟨_,τ,hcut,hb,he,hl,?_⟩
  by_cases hn : τ ∈ range (horizontalRow k 0)
  · exact hG.tests_terminal hn
  exact htest i _ τ (hcut.enlarge hR) ⟨hb,hn,he⟩

/-- All active labels are nested along their actual order, including
those which are not coordinates of the initial terminal row. -/
theorem RelayTable.nested (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : Q ⊆ E) (hi : i ∈ relaySites k μ G E Q)
    (hj : j ∈ relaySites k μ G E Q) (hji : j ≤ i) : G (b j) ⊆ G (b i) := by
  have hj' := h.active j hj
  have hi' := h.active i hi
  apply hj'.test
  exact terminal_tcf_support hk hp hj'.cut.ultra hj'.value
    ((V j).eventually_mono hj'.cut.sites
      (fun t ht => hi'.cover t (hs ht.1) (lt_of_lt_of_le ht.2 hji)))

end InfinitaryCombinatorics.PCF

/-!
# The full bounded-ideal tower at a club of cuts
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- The same b is fixed at every level. In particular the recursion is
not limited to pairs of defective cuts, and it is an actual scale on
the bounded ideal of every cofinal subfamily. -/
structure RecurrentPrefixTower (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q T : Set (Point δ))
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop where
  table : RelayTable k μ G E Q V b
  club : IsClub T
  sub : T ⊆ Q
  active : T ⊆ relaySites k μ G E Q
  accumulates : T ⊆ StrictLimitPoints (relaySites k μ G E Q)
  interleaved : ∀ i ∈ T, ∀ j ∈ T, i < j → b i < k j
  over : ∀ i ∈ T, k i < b i
  maximum : ∀ i ∈ T, PrefixTop k E i (b i)
  nested : ∀ i ∈ T, ∀ j ∈ T, j ≤ i → G (b j) ⊆ G (b i)
  missed : PcfProject.Stationary {i ∈ T | b i ∉ range (horizontalRow k 0)}
  sharp : ∀ i ∈ T, b i ∉ range (horizontalRow k 0) → omegaSquareStep (k i) < b i
  recursive : ∀ i ∈ T, ∀ S ⊆ relaySites k μ G E Q, ∀ hi : i ∈ StrictLimitPoints S,
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hi.1)) (length (b i))

theorem RecurrentPrefixTower.restrict (h : RecurrentPrefixTower k μ G E Q T V b)
    (hs : S ⊆ T) (hi : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hi.1)) (length (b i)) :=
  h.recursive i (strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono hs hi)) S (hs.trans h.active) hi

theorem RecurrentPrefixTower.strict (h : RecurrentPrefixTower k μ G E Q T V b) :
    StrictMonoOn b T :=
  fun i hi j hj hij => (h.interleaved i hi j hj hij).trans (h.over j hj)

end InfinitaryCombinatorics.PCF

/-!
# Stationarity survives the second pass and the final club thinning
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem FiniteRowClub.active_defects (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hq : IsClub Q)
    (hG : JechSystem (rowArray k) G) (htest : TestsDefects k μ G R) (hR : Q ⊆ R)
    (hs : Q ⊆ E) (hdm : DominantTrace k μ G E Q) (h : RelayTable k μ G E Q V b) :
    PcfProject.Stationary {i ∈ relaySites k μ G E Q | b i ∉ range (horizontalRow k 0)} := by
  obtain ⟨Z,hZ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hq
  apply stationary_mono _ hst
  rintro i ⟨_,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hZ)
  have ht : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  have hr := htest.relay hR hdm hcut ht
  have hi : i ∈ relaySites k μ G E Q := ⟨U,τ,hr⟩
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have heq := ((h.active i hi).top h0 hp hG hs).unique (hr.top h0 hp hG hs)
  exact ⟨hi,heq.symm ▸ hn⟩

theorem RelayTable.spaced_club (h : RelayTable k μ G E Q V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∃ X : Set (Point δ), IsClub X ∧
      ∀ j ∈ X, ∀ i ∈ relaySites k μ G E Q, i < j → b i < k j := by
  have hx (i : Point δ) : ∃ j, i ∈ relaySites k μ G E Q → b i < k j := by
    by_cases hi : i ∈ relaySites k μ G E Q
    · obtain ⟨j,hj⟩ := he _ (h.active i hi).below
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun h' => (hi h').elim⟩
  choose g hbound using hx
  obtain ⟨X,hX,hcl⟩ := club_closed_below hd hu g
  exact ⟨X,hX,fun j hj i hi hlt => (hbound i hi).trans (hg (hcl j hj i hlt))⟩

end InfinitaryCombinatorics.PCF

/-!
# Repeated prefix testing with the original receiver hypotheses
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- Pin the additional labels *before* constructing the second
terrace. An arbitrary second generator system need not test them. -/
theorem ReceiverData.second_pass (h : ReceiverData k μ C D B P r f)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hr : R ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ D₁ G P₁ r₁ f₁, ReceiverData k μ R D₁ G P₁ r₁ f₁ ∧ TestsDefects k μ G R := by
  obtain ⟨G,hG,ht⟩ := hdm.marked_system (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j))
  have hs (i) (hi : i ∈ R) := hc.singular hg (h.limits _ (hr hi)) hu (hk i)
  have hrow (n) (ρ) (hρ : ρ < μ)
      (hon : OnSupport (fun j => finStep (k j) (n+1)) R ρ) :=
    h.rows n ρ hρ (hon.mono (hr.trans h.sub))
  obtain ⟨P',r',hl⟩ := traceTerrace_of_club hd hu hk hG hw hR hs hrow
  obtain ⟨D',hd',hD',hl',f',hle,ht'⟩ := hl.receiver_tests hm hd hu hk hb hg hc hw hG hR
  exact ⟨D',G,P',r',f',⟨hR,hrow,hD',hd',hl',hG,hl,hle,ht'⟩,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# A recurrent separated tower after the second dominant pass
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem FiniteRowClub.reflected_tower (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (h : ReceiverData k μ C D G P r f)
    (htest : TestsDefects k μ G C) (hE : E ⊆ D)
    (hR : IsClub R) (hr : R ⊆ E) (hdm : DominantTrace k μ G E R) :
    ∃ Q ⊆ R, IsClub Q ∧ DominantTrace k μ G E Q ∧
      ∃ T V b, RecurrentPrefixTower k μ G E Q T V b := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨Q,hq,hQ,href⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hr.trans hE)
  have hsharp := hdm.sharp hu hk hc hg hw h.system hr hq hQ href
  have hd' : DominantTrace k μ G E Q := fun i W ν hW => hdm i W ν (hW.enlarge hq)
  have hs := hq.trans hr
  have hQ' := (hs.trans hE).trans h.sub
  obtain ⟨V,b,hb'⟩ := exists_relay_table h0 μ G E Q
  have hst := hf.active_defects hm hd hu hk hb hg hc he hw hbad hQ
    h.system htest hQ' hs hd' hb'
  let S := relaySites k μ G E Q
  have hco : IsCofinal S := by
    intro i
    obtain ⟨j,hj,hle⟩ := stationary_isCofinal hst i
    exact ⟨j,hj.1,hle⟩
  obtain ⟨X,hX,hsp⟩ := hb'.spaced_club hd hu hg he
  let T := StrictLimitPoints S ∩ X
  have hT : IsClub T := (strictLimitPoints_isClub hcf hco).inter hcf hX
  have ha : T ⊆ S := fun _ hi => hb'.limit_mem h0 hp h.system hs hQ' htest hco hi.1
  have ht : T ⊆ Q := fun j hj =>
    strictLimitPoints_subset_of_dirSupClosed hQ.dirSupClosed
      (hb'.active j (ha hj)).cut.strict_limit
  refine ⟨Q,hq,hQ,hd',T,V,b,hb',hT,ht,ha,inter_subset_left,
    fun i hi j hj hlt => hsp j hj.2 i (ha hi) hlt,?_,
    fun j hj => (hb'.active j (ha hj)).top h0 hp h.system hs,
    fun _ hi _ hj hle => hb'.nested h0 hp hs (ha hi) (ha hj) hle,?_,?_,
    fun _ hi _ hS hl => hb'.bounded h0 hp h.system hs (ha hi) hS hl⟩
  · intro j hj
    have hj' := h.limits j (hs.trans hE (ht hj))
    have hw' := hb'.active j (ha hj)
    exact hw'.cut.lower hc hg hj' (hc.singular hg hj' hu (hk j))
      (fun l => rowArray_regular h0 (l,0)) (base_lt_horizontalRow k 0) hw'.value
  · refine stationary_mono ?_ (stationary_inter_isClub hcf hst hT)
    exact fun _ hj => ⟨hj.2,hj.1.2⟩
  intro j hj hn
  have hw' := hb'.active j (ha hj)
  exact (hsharp j _ _ hw'.cut ⟨hw'.below,hn,hw'.value⟩).1

end InfinitaryCombinatorics.PCF

/-!
# Stationary marked omissions or actual full-prefix recurrence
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- A consequence of failure of the exact club conclusion, not a proof
of that conclusion. On the marked side the marker may come from
either pass. No identification of their generator systems is made. -/
theorem FiniteRowClub.omissions_or_recurrence (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D G P r f, ReceiverData k μ C D G P r f ∧
      ((∃ d, PcfProject.Stationary {l | MarkedTrace k μ G D P r f d l}) ∨
        ∃ E ⊆ D, IsClub E ∧ ∃ Q ⊆ E, IsClub Q ∧ DominantTrace k μ G E Q ∧
          ∃ T V b, RecurrentPrefixTower k μ G E Q T V b) := by
  obtain ⟨C,hC,D,B,P,r,f,h,hh⟩ := hf.omissions_or_tops hm hd hu hk hb hg hc he hw hbad hA
  rcases hh with hm'|⟨E,hE,_,R,hR,hRc,hdm,_⟩
  · exact ⟨C,hC,D,B,P,r,f,h,Or.inl hm'⟩
  have hsub := hR.trans hE
  obtain ⟨D',G,P',r',f',h',htest⟩ := h.second_pass hm hd hu hk hb hg hc hw hsub hRc hdm
  refine ⟨R,(hsub.trans h.sub).trans hC,D',G,P',r',f',h',?_⟩
  by_cases hz : PcfProject.Stationary {l ∈ D' | PersistentOmission k μ G D' l}
  · exact Or.inl (h'.marked hd hu hk hz)
  obtain ⟨E',he',hec,R',hr',hrc,hdom⟩ :=
    hf.dominant_of_nonstationary hm hd hu hk hb hg hc hw h'.club h'.system hz
  obtain ⟨Q,hq,hQ,hq',ht⟩ := hf.reflected_tower hm hd hu hk hb hg hc he hw hbad
    h' htest he' hrc hr' hdom
  exact Or.inr ⟨E',he',hec,Q,hq.trans hr',hQ,hq',ht⟩

end InfinitaryCombinatorics.PCF
