import InfinitaryCombinatorics.PCF.Sh805.DominantTerminalPanel

/-!
# The two literal Fubini orders of the inner source law and a height law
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
structure FreeHeights (L : Ideal (ULift.{u} ℕ)) : Prop where
  ultra : L.IsUltrafilterDual
  tail : ∀ n : ℕ, L.Eventually fun m => n ≤ m.down

def heightSlice (U : Ideal (Point δ)) (n : ULift.{u} ℕ) : Ideal (Point δ × ℕ) :=
  U.pushforward fun t => (t,n.down+1)

def siteColumn (L : Ideal (ULift.{u} ℕ)) (t : Point δ) : Ideal (Point δ × ℕ) :=
  L.pushforward fun n => (t,n.down+1)

def heightsOutside (U : Ideal (Point δ)) (L : Ideal (ULift.{u} ℕ)) : Ideal (Point δ × ℕ) :=
  L.fubini (heightSlice U)

def sitesOutside (U : Ideal (Point δ)) (L : Ideal (ULift.{u} ℕ)) : Ideal (Point δ × ℕ) :=
  U.fubini (siteColumn L)

theorem FreeHeights.left (h : FreeHeights L) (hU : U.IsUltrafilterDual) :
    (heightsOutside U L).IsUltrafilterDual :=
  h.ultra.fubini _ (fun _ => hU.pushforward _)

theorem FreeHeights.right (h : FreeHeights L) (hU : U.IsUltrafilterDual) :
    (sitesOutside U L).IsUltrafilterDual :=
  hU.fubini _ (fun _ => h.ultra.pushforward _)

theorem FreeHeights.terminal (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (he : (siteColumn L j).Eventually (· ∈ (B ν))) : (j,0) ∈ B ν := by
  by_contra hn
  obtain ⟨m,hm⟩ := missing_pure_tail hk hw hB hn
  exact h.ultra.1.not_eventually_of_forall_not
    (P := fun n => m ≤ n.down ∧ (j,n.down+1) ∈ B ν)
    (fun n hn' => hm n.down hn'.1 hn'.2) (L.eventually_and (h.tail m) he)

theorem FreeHeights.row (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hl : ν < μ) (ha : RowAnchor μ B j U)
    (he : (heightsOutside U L).Eventually (· ∈ (B ν))) : (j,0) ∈ B ν := by
  apply h.terminal hk hw hB
  change L.Eventually fun n => (j,n.down+1) ∈ B ν
  exact L.eventually_mono ((Ideal.fubini_eventually_iff L (heightSlice U) _).mp he)
    (fun n hn => ha n.down ν hl hn)

end InfinitaryCombinatorics.PCF

/-!
# Vertical minimal pp gives the original terminal value for every free height law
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem FreeHeights.at_site (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (j : Point δ) :
    HasTrueCofinality (frame (rowArray k) (siteColumn L j)) (length (horizontalRow k 0 j)) := by
  have hr := rowArray_regular hk
  have hs := rowArray_progressive hk hp
  have hJ : (siteColumn L j).IsUltrafilterDual := h.ultra.pushforward _
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed hr hJ
  have he := (hJ.small_or_compl_small _).resolve_left
    (ultra_generator hr hs (hB.generates ν) hJ hv)
  have hl : horizontalRow k 0 j ≤ ν := Order.lt_succ_iff.mp
    ((below_iff_onSupport hr).mp (hB.generates ν).small _
      (subset_pcfClosure hr _ (h.terminal hk hw hB he)))
  obtain ⟨a,ha⟩ := omegaStep_tail (hk j) hr hs (hw j) (r := fun n => (j,n+1))
    (fun _ => rfl) (hB.generates _)
  have hv' : (siteColumn L j).Eventually (· ∈ (B (horizontalRow k 0 j))) :=
    L.eventually_mono (h.tail a) fun n hn => ha _ hn
  exact (le_antisymm (hB.tcf_le_of_mem hJ hv hv') hl) ▸ hv

theorem FreeHeights.sites (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length ν)) :
    HasTrueCofinality (frame (rowArray k) (sitesOutside U L)) (length ν) := by
  have hs (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨t,_|n⟩
    · exact (hp t).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp t).trans (lt_finStep_succ _ _)
  exact fubini_tcf (rowArray_regular hk) hs (siteColumn L)
    (fun _ => h.ultra.pushforward _) (h.at_site hk hp hw hB) hU ht

end InfinitaryCombinatorics.PCF

/-!
# Read the pure values of each fixed source law before choosing any height filters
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
def PureProfile (k : Point δ → Cardinal.{u}) (V : Point δ → Ideal (Point δ))
    (s : Point δ → ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  ∀ j n, HasTrueCofinality (frame (pairedRow k (fun _ => n.down)) (V j)) (length (s j n))

theorem TerminalPanel.pure (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) : ∃ s, PureProfile k V s := by
  choose z _ hz using fun j (n : ULift.{u} ℕ) => ultra_tcf_indexed
    (a := pairedRow k (fun _ => n.down))
    (fun t => rowArray_regular hk (t,n.down+1)) (h.law j).ultra
  exact ⟨z,hz⟩

theorem PureProfile.regular (h : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j)
    (hv : ∀ j, (V j).IsUltrafilterDual) (j n) : (s j n).IsRegular := by
  obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n.down))
    (fun t => rowArray_regular hk (t,n.down+1)) (hv j)
  exact unique_tcf _ ht (h j n) ▸ hρ

theorem PureProfile.heights (h : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hv : (V j).IsUltrafilterDual) (hL : FreeHeights L)
    (ht : HasTrueCofinality (frame (s j) L) (length ν)) :
    HasTrueCofinality (frame (rowArray k) (heightsOutside (V j) L)) (length ν) := by
  have hs (x) : #(ULift.{u} ℕ) < rowArray k x := by
    simp only [mk_uLift,mk_nat,lift_aleph0]
    rcases x with ⟨t,_|n⟩
    · exact (hk t).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk t).trans_lt (lt_finStep_succ _ _)
  exact fubini_tcf (rowArray_regular hk) hs (heightSlice (V j))
    (fun _ => hv.pushforward _)
    (fun n => (raw_height_iff hk hp hv _ _).mpr (h j n)) hL.ultra ht

end InfinitaryCombinatorics.PCF

/-!
# An anchored profile is capped by its own terminal value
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem TerminalPanel.heights_top (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hJ : ∀ j, FreeHeights (J j)) :
    U.Eventually fun j => (heightsOutside (V j) (J j)).Eventually (· ∈ (B (b j))) := by
  apply U.eventually_mono h.anchored
  rintro j ⟨Y,_,w,hp',hv,_⟩
  have ht := terminal_generator_large hk hp hB hv.ultra (h.value j)
  apply (Ideal.fubini_eventually_iff (J j) (heightSlice (V j)) _).mpr
  apply (J j).eventually_mono ((hJ j).tail w)
  intro n hn
  change (V j).Eventually fun t => (t,n.down+1) ∈ B (b j)
  exact (V j).eventually_mono ((V j).eventually_and hv.sites ht)
    fun t h' => hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 _ hn)

theorem TerminalPanel.heights_cap (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hJ : ∀ j, FreeHeights (J j))
    (hc : ∀ j, HasTrueCofinality (frame (rowArray k) (heightsOutside (V j) (J j))) (length (c j))) :
    U.Eventually fun j => c j ≤ b j :=
  U.eventually_mono (h.heights_top hk hp hB hJ)
    fun j hj => hB.tcf_le_of_mem ((hJ j).left (h.law j).ultra) (hc j) hj

end InfinitaryCombinatorics.PCF

/-!
# Height laws may vary arbitrarily from one anchor to the next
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem ExactPanel.transposed (h : ExactPanel k μ B R i U τ V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hτ : TerminalDefect k μ U τ) (hJ : ∀ j, FreeHeights (J j)) :
    HasTrueCofinality
      (frame (rowArray k) (U.fubini fun j => heightsOutside (V j) (J j))) (length τ) := by
  let W (j) := heightsOutside (V j) (J j)
  have hH : (U.fubini W).IsUltrafilterDual :=
    hu.fubini W (fun j => (hJ j).left (h.law j).ultra)
  obtain ⟨γ,_,hv⟩ := ultra_tcf_indexed (rowArray_regular hk) hH
  have hmem := terminal_generator_large hk hp hB
    (hu.fubini V (fun j => (h.law j).ultra)) h.joint_value
  have hle : γ ≤ τ := by
    apply hB.tcf_le_of_mem hH hv
    apply (Ideal.fubini_eventually_iff U W _).mpr
    apply U.eventually_mono (U.eventually_and h.anchored
      ((Ideal.fubini_eventually_iff U V _).mp hmem))
    rintro j ⟨⟨Y,_,w,hp',hy,_⟩,hj⟩
    apply (Ideal.fubini_eventually_iff (J j) (heightSlice (V j)) _).mpr
    apply (J j).eventually_mono ((hJ j).tail w)
    intro n hn
    change (V j).Eventually fun t => (t,n.down+1) ∈ B τ
    exact (V j).eventually_mono ((V j).eventually_and hy.sites hj)
      fun t h' => hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 _ hn)
  have hγ := (hH.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp) (hB.generates γ) hH hv)
  have hge : τ ≤ γ := by
    apply terminal_le_of_mem hk hp hB hu hτ.value
    apply U.eventually_mono (U.eventually_and h.anchored
      ((Ideal.fubini_eventually_iff U W _).mp hγ))
    rintro j ⟨⟨_,_,_,_,_,ha⟩,hj⟩
    exact (hJ j).row hk hw hB (hle.trans_lt hτ.below) ha hj
  exact (le_antisymm hle hge) ▸ hv

end InfinitaryCombinatorics.PCF

/-!
# The very same value for both orders and for the profile of the swapped inner products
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
structure JointOrders (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (τ : Cardinal.{u}) (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u})
    (s : Point δ → ULift.{u} ℕ → Cardinal.{u}) (J : Point δ → Ideal (ULift.{u} ℕ))
    (c : Point δ → Cardinal.{u}) : Prop where
  regular : ∀ j, (c j).IsRegular
  site : ∀ j, HasTrueCofinality (frame (rowArray k) (sitesOutside (V j) (J j))) (length (b j))
  pure : ∀ j, HasTrueCofinality (frame (s j) (J j)) (length (c j))
  height : ∀ j, HasTrueCofinality (frame (rowArray k) (heightsOutside (V j) (J j))) (length (c j))
  bound : U.Eventually fun j => c j ≤ b j
  profile : HasTrueCofinality (frame c U) (length τ)
  before : HasTrueCofinality
    (frame (rowArray k) (U.fubini fun j => sitesOutside (V j) (J j))) (length τ)
  after : HasTrueCofinality
    (frame (rowArray k) (U.fubini fun j => heightsOutside (V j) (J j))) (length τ)

theorem ExactPanel.exchange (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hτ : TerminalDefect k μ U τ) (hJ : ∀ j, FreeHeights (J j)) :
    ∃ c, JointOrders k U τ V b s J c := by
  have hr (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨t,_|n⟩
    · exact (hp t).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp t).trans (lt_finStep_succ _ _)
  have hV (j) := (h.law j).ultra
  choose c hc hv using fun j => ultra_tcf_indexed (hs.regular hk hV j) (hJ j).ultra
  have hs' (j) := (hJ j).sites hk hp hw hB (hV j) (h.value j)
  have ht (j) := hs.heights hk hp (hV j) (hJ j) (hv j)
  have hy := h.transposed hk hp hw hB hu hτ hJ
  refine ⟨c,hc,hs',hv,ht,h.heights_cap hk hp hB hJ ht,?_,
    fubini_tcf (rowArray_regular hk) hr _ (fun j => (hJ j).right (hV j)) hs' hu h.profile_value,hy⟩
  obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed hc hu
  have hi := fubini_tcf (rowArray_regular hk) hr _
    (fun j => (hJ j).left (hV j)) ht hu hγ
  exact unique_tcf _ hi hy ▸ hγ

end InfinitaryCombinatorics.PCF

/-!
# A repeated finite slot for the same original height law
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
/-- Only true cofinalities of actual cut laws count; a generator contact
or a formal label is not an entry. A height can have fewer than N entries. -/
def NarrowAlong (k : Point δ → Cardinal.{u}) (R : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (L : Ideal (ULift.{u} ℕ)) : Prop :=
  ∃ N : ℕ, L.Eventually fun n =>
    ∃ a : Fin N → Cardinal.{u}, ∀ γ < τ,
      AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range a

theorem ExactPanel.narrow_slot (h : ExactPanel k μ B R i U τ V b)
    (hs : PureProfile k V s) (hu : U.IsUltrafilterDual)
    (hL : FreeHeights L) (hn : NarrowAlong k R i τ L) :
    ∃ x, U.Eventually fun j => L.Eventually fun n => s j n = s x n := by
  classical
  obtain ⟨M,hm⟩ := hn
  have hex (n : ULift.{u} ℕ) :
      ∃ a : Fin M → Cardinal.{u}, (∃ z : Fin M → Cardinal.{u}, ∀ γ < τ,
      AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range z) →
      ∀ γ < τ, AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range a := by
    by_cases hb : ∃ z : Fin M → Cardinal.{u}, ∀ γ < τ,
        AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range z
    · exact ⟨hb.choose,fun _ => hb.choose_spec⟩
    exact ⟨fun _ => 0,fun h' => (hb h').elim⟩
  choose z hz using hex
  obtain ⟨e,_,he⟩ := hu.exists_eventually_of_finset_cover
    (P := fun e j => L.Eventually fun n => s j n = z n e)
    Finset.univ (U.eventually_mono (h.exits 0) (by
      rintro j ⟨_,_,_,a,ha⟩
      apply hL.ultra.exists_eventually_of_finset_cover
        (P := fun e n => s j n = z n e) Finset.univ
      apply L.eventually_mono (L.eventually_and hm (hL.tail a))
      rintro n ⟨h1,h2⟩
      obtain ⟨_,_,hlt,_,hv⟩ := ha _ h2
      obtain ⟨r,hr⟩ := hz n h1 (s j n) ((unique_tcf _ (hs j n) hv).trans_lt hlt)
        ⟨V j,h.law j,hs j n⟩
      exact ⟨r,Finset.mem_univ _,hr.symm⟩))
  have hx : ∃ x, L.Eventually fun n => s x n = z n e := by
    by_contra h'
    exact hu.1.not_eventually_of_forall_not (fun j hj => h' ⟨j,hj⟩) he
  obtain ⟨x,hx⟩ := hx
  exact ⟨x,U.eventually_mono he fun _ hj =>
    L.eventually_mono (L.eventually_and hj hx) fun _ hv => hv.1.trans hv.2.symm⟩

end InfinitaryCombinatorics.PCF

/-!
# Common height trace and the true inner value, not just a bound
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem JointOrders.common (h : JointOrders k U τ V b s (fun _ => L) c)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual) (hv : ∀ j, (V j).IsUltrafilterDual)
    (hL : FreeHeights L) (ht : τ.IsRegular)
    (he : U.Eventually fun j => L.Eventually fun n => s j n = s i n) :
    U.Eventually fun j => c j = τ := by
  have hi : U.Eventually fun j => c j = c i := by
    apply U.eventually_mono he
    intro j hj
    exact unique_tcf _ (tcf_of_eventual_eq (hs.regular hk hv j)
      (hs.regular hk hv i) hL.ultra.1 (h.regular j) hj (h.pure j)) (h.pure i)
  have hm : #(Point δ) < c i := by
    have hI := hL.left (hv i)
    have hon : OnSupport (rowArray k) univ (c i) := ⟨_,hI,hI.1,h.height i⟩
    obtain ⟨⟨x,_|n⟩,_,hx⟩ := hon.lower (rowArray_regular hk)
    · exact ((hp x).trans ((lt_omegaStep _).trans (Order.lt_succ _))).trans_le hx
    exact ((hp x).trans (lt_finStep_succ _ _)).trans_le hx
  have hh : τ = c i := unique_tcf _
    (tcf_of_eventual_eq h.regular (fun _ => h.regular i) hu.1 ht hi h.profile)
    (constant_tcf (h.regular i) hm hu.1)
  exact U.eventually_mono hi fun _ hj => hj.trans hh.symm

end InfinitaryCombinatorics.PCF

/-!
# The same inner value in both orders along narrow pure rows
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
/-- The outside law is fixed, and the inside height law is arbitrary
but common. This is a statement about true products, not just labels. -/
def SameInnerOrder (k : Point δ → Cardinal.{u}) (τ : Cardinal.{u})
    (V : Ideal (Point δ)) (L : Ideal (ULift.{u} ℕ))
    (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) V) (length τ) ∧
  HasTrueCofinality (frame a L) (length τ) ∧
  HasTrueCofinality (frame (rowArray k) (sitesOutside V L)) (length τ) ∧
  HasTrueCofinality (frame (rowArray k) (heightsOutside V L)) (length τ)

theorem ExactPanel.common_law (h : ExactPanel k μ B R i U τ V b)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hτ : TerminalDefect k μ U τ) (hL : FreeHeights L) (hn : NarrowAlong k R i τ L) :
    U.Eventually fun j => SameInnerOrder k τ (V j) L (s j) := by
  obtain ⟨c,hc⟩ := h.exchange hs hk hp hw hB hu hτ (J := fun _ => L) (fun _ => hL)
  obtain ⟨x,hx⟩ := h.narrow_slot hs hu hL hn
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed hc.regular hu
  have ht : τ.IsRegular := unique_tcf _ hv hc.profile ▸ hρ
  have hm := hc.common hs hk hp hu (fun j => (h.law j).ultra) hL ht hx
  apply U.eventually_mono (U.eventually_and hm hc.bound)
  rintro j ⟨h1,h2⟩
  have he : b j = τ := le_antisymm (h.cap j) (h1 ▸ h2)
  exact ⟨he ▸ h.value j,h1 ▸ hc.pure j,he ▸ hc.site j,h1 ▸ hc.height j⟩

end InfinitaryCombinatorics.PCF

/-!
# Anchored exchange before any height-law choices on one reflected club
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

  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
/-- No width condition for the three-law exchange. The last assertion
upgrades that conclusion to agreement at inner laws for narrow rows. -/
theorem ReceiverData.fubini_exchange (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧ ∀ i U τ, CutLaw T i U →
      TerminalDefect k μ U τ → ∃ V b s, ExactPanel k μ B R i U τ V b ∧ PureProfile k V s ∧
        (∀ J : Point δ → Ideal (ULift.{u} ℕ), (∀ j, FreeHeights (J j)) → ∃ c, JointOrders k U τ V b s J c) ∧
        ∀ L, FreeHeights L → NarrowAlong k R i τ L →
          U.Eventually fun j => SameInnerOrder k τ (V j) L (s j) := by
  obtain ⟨Y,hy,hY,hf,hp⟩ := h.exact_panels hd hu hk hc hg he hw hdm hRE hED hR
  refine ⟨Y,hy,hY,hf,?_⟩
  intro i U τ hU ht
  obtain ⟨V,b,hv,_⟩ := hp i U τ hU ht
  have hk' (j) := (hu.trans (hk j)).le
  have hp' (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨s,hs⟩ := hv.pure hk'
  exact ⟨V,b,s,hv,hs,
    fun _ hJ => hv.exchange hs hk' hp' hw h.system hU.ultra ht hJ,
    fun _ hL hn => hv.common_law hs hk' hp' hw h.system hU.ultra ht hL hn⟩

end InfinitaryCombinatorics.PCF
