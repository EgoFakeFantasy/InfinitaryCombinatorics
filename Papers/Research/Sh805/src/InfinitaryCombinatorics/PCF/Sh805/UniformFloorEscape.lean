import InfinitaryCombinatorics.PCF.Sh805.TerminalFloorDichotomy

/-!
# A finite lower cover can be avoided at the anchor and along its whole vertical tail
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
def MissFloor (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (F : Set (Point δ)) (j : Point δ) : Prop :=
  ∀ t ∈ F, (j,0) ∉ B (horizontalRow k 0 t)

theorem FloorCover.missed (h : FloorCover k B C i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    U.Eventually (MissFloor k B F) := by
  classical
  apply (hu.eventually_or_eventually_not (MissFloor k B F)).resolve_right
  intro hcov
  obtain ⟨t,ht',hm⟩ := hu.exists_eventually_of_finset_cover
    (P := fun t j => (j,0) ∈ B (horizontalRow k 0 t)) h.finite.toFinset
    (U.eventually_mono hcov (by
      intro j hj
      unfold MissFloor at hj
      push Not at hj
      obtain ⟨x,hx,hx'⟩ := hj
      exact ⟨x,h.finite.mem_toFinset.mpr hx,hx'⟩))
  exact (h.label _ (h.finite.mem_toFinset.mp ht')).1.not_ge
    (terminal_le_of_mem hk hp hB hu ht hm)

theorem MissFloor.rows (h : MissFloor k B F j) (hf : F.Finite)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    ∃ a, ∀ n ≥ a, ∀ t ∈ F, (j,n+1) ∉ B (horizontalRow k 0 t) := by
  classical
  choose! a ha using fun t ht => missing_pure_tail hk hw hB (h t ht)
  obtain ⟨m,hm⟩ := (hf.image a).bddAbove
  exact ⟨m,fun n hn t ht => ha t ht n ((hm (mem_image_of_mem a ht)).trans hn)⟩

end InfinitaryCombinatorics.PCF

/-!
# The next law must avoid the entire old address spectrum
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
theorem FloorCover.mem_cap (h : FloorCover k B (terminalFloor k B R d) i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) {x : Point δ × ℕ}
    (hx : OnSupport (rowArray k) (addressSlab k B R i d) (rowArray k x)) :
    ∃ t ∈ F, x ∈ B (horizontalRow k 0 t) := by
  classical
  obtain ⟨H,hH,hp',ht⟩ := hx
  have he : H.Eventually (· ∈ (addressSlab k B R i d)) := (hH.small_or_compl_small _).resolve_left hp'
  obtain ⟨t,ht',hv⟩ := hH.exists_eventually_of_finset_cover
    (P := fun t x => x ∈ B (horizontalRow k 0 t)) h.finite.toFinset
    (H.eventually_mono he (by
      intro x h'
      obtain ⟨y,hy,hy'⟩ := h.controls_slab hk hp hB x h'
      exact ⟨y,h.finite.mem_toFinset.mpr hy,hy'⟩))
  exact ⟨t,h.finite.mem_toFinset.mp ht',
    (hB.closed _).subset ⟨H,hH,fun hs => (hH.small_iff_not_eventually _).mp hs hv,ht⟩⟩

theorem FloorCover.terminal_cap (h : FloorCover k B C i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hx : AtTail (horizontalRow k 0) C i (horizontalRow k 0 j)) :
    ∃ t ∈ F, (j,0) ∈ B (horizontalRow k 0 t) := by
  obtain ⟨D,hD,hv⟩ := hx
  obtain ⟨s,hs,he⟩ := h.covers D hD
  have hf (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨u,_|n⟩
    · exact (hp u).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp u).trans (lt_finStep_succ _ _)
  have hz := hD.ultra.pushforward (fun x => (x,0))
  exact ⟨s,hs,(hB.closed _).subset ⟨_,hz,fun hn => (hz.small_iff_not_eventually _).mp hn he,
    (readout_tcf_iff (fun x => (x,0)) (rowArray_regular hk) hf hD.ultra _).mpr hv⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# One anchored law handles every sufficiently high row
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
structure FloorDeparture (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (d m : ℕ) (α : Point δ)
    (w : ℕ) (Y : Ideal (Point δ)) (t : Point δ) : Prop where
  law : CutLaw (terminalFloor k B R w) i Y
  terminal : HasTrueCofinality (frame (horizontalRow k 0) Y) (length (horizontalRow k 0 t))
  missed : ¬ AtTail (horizontalRow k 0) (terminalFloor k B R d) i (horizontalRow k 0 t)
  bounds : horizontalRow k 0 t < k α ∧ k α < τ
  rows : ∃ a : ℕ, ∀ n ≥ a,
    ∃ s, omegaStep^[m] (k i) ≤ k s ∧ finStep (k s) (n+1) ≤ horizontalRow k 0 t ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) Y) (length (finStep (k s) (n+1))) ∧
      ¬ OnSupport (rowArray k) (addressSlab k B R i d) (finStep (k s) (n+1))

theorem FloorDeparture.grows (h : FloorDeparture k B R i τ d m β w Y j) : d < w :=
  lt_of_not_ge fun hw => h.missed ⟨_,h.law.enlarge (terminalFloor_mono hw),h.terminal⟩

theorem FloorDeparture.no_earlier (h : FloorDeparture k B R i τ d m β w Y j)
    (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ a ≥ d, ∀ n ≥ a, ∃ s, TailAddress k (terminalFloor k B R w) i n s ∧
      ¬ TailAddress k (terminalFloor k B R d) i n s := by
  obtain ⟨a,ha⟩ := h.rows
  refine ⟨max d a,le_max_left _ _,fun n hn => ?_⟩
  obtain ⟨s,_,_,hs,hout⟩ := ha n (max_le_iff.mp hn).2
  exact ⟨s,⟨_,h.law,hs⟩,fun h' => hout (subset_pcfClosure
    (a := rowArray k) (rowArray_regular hk) _
      (show (s,n+1) ∈ addressSlab k B R i d from
        ⟨n,(max_le_iff.mp hn).1,s,rfl,h'⟩))⟩

end InfinitaryCombinatorics.PCF

/-!
# Escape through the anchor is preserved by the same law, not just its terminal name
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
theorem RowAnchor.depart (ha : RowAnchor μ B j Y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hlt : τ < μ)
    (hs : C ⊆ R) (hpl : TracePlateau k μ B C w) (hy : CutLaw C i Y)
    (hF : FloorCover k B (terminalFloor k B R d) i τ F) (hj : MissFloor k B F j)
    (hv : HasTrueCofinality (frame (horizontalRow k 0) Y) (length (horizontalRow k 0 β)))
    (hb : horizontalRow k 0 β < k α) (hhi : k α < τ)
    (hrows : BlockRowsBelow k i τ m Y) :
    FloorDeparture k B R i τ d m α w Y β := by
  refine ⟨hy.enlarge (hpl.sub_floor hs),hv,?_,⟨hb,hhi⟩,?_⟩
  · intro ht
    obtain ⟨t,ht',he⟩ := hF.terminal_cap hk hp hB ht
    have he' := ha.terminal hk hw hB hpl hy (hb.trans (hhi.trans hlt))
      (terminal_generator_large hk hp hB hy.ultra hv)
    exact hj _ ht' (hB.transitive _ (β,0) he he')
  obtain ⟨σ,_,hv',a,hr⟩ := hrows
  obtain ⟨b,hb'⟩ := hj.rows hF.finite hk hw hB
  refine ⟨max a b,fun n hn => ?_⟩
  obtain ⟨s,hlo,hl,hle,hv''⟩ := hr n (max_le_iff.mp hn).1
  refine ⟨s,hlo,hle.trans_eq (unique_tcf _ hv' hv),hv'',fun ho => ?_⟩
  obtain ⟨t,ht,he⟩ := hF.mem_cap hk hp hB (x := (s,n+1)) ho
  exact hb' _ (max_le_iff.mp hn).2 t ht (hB.transitive _ (s,n+1) he
    (ha.at_value hk hp hB hy.ultra hv'' (hl.trans hlt)))

end InfinitaryCombinatorics.PCF

/-!
# The original large sets supply departures above every earlier floor and cardinal bound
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
theorem ExactPanel.escape_names (h : ExactPanel k μ B R i U τ V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hU : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hn : ¬ OnOneFloor k B R i τ) :
    ∃ g α, NamedProjection k μ i U τ b g α := by
  rcases h.selection hU with heq|⟨g,hg'⟩
  · exfalso
    apply hU.1.not_eventually_of_forall_not _ (U.eventually_and heq h.anchored)
    rintro j ⟨hj,C,hs,w,hw,hv,_⟩
    exact hn ⟨w,V j,hv.enlarge (hw.sub_floor hs),hj ▸ h.value j⟩
  exact ⟨g,h.project hu hk hc hg he hU ht hg'⟩

theorem NamedProjection.open_band (h : NamedProjection k μ i U τ b g α)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hξ : ν < k α) :
    U.Eventually fun j => ν < k (g j) ∧ horizontalRow k 0 (g j) < k α := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ h.cut.strict_limit
  have hsing := hc.singular hg hl hu (hk α)
  obtain ⟨t,ht,ht'⟩ := hc α hl ν hξ
  change (U.pushforward g).Eventually fun t => ν < k t ∧ horizontalRow k 0 t < k α
  exact (U.pushforward g).eventually_mono
    ((U.pushforward g).eventually_and h.cut.sites (h.cut.finalSeg t ht))
    fun _ hj => ⟨ht'.trans (hg hj.2),
      hsing.isSuccLimit.succ_lt (h.cut.terminal_gap hu hk hg hsing h.value hj.1.2)⟩

theorem ExactPanel.departures (h : ExactPanel k μ B R i U τ V b)
    (hy : NamedProjection k μ i U τ b g α)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hx : AllSlabsLow k B R i τ)
    (d m : ℕ) (hξ : ν < k α) :
    U.Eventually fun j => ν < k (g j) ∧
      ∃ w, FloorDeparture k B R i τ d m α w (V j) (g j) := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF,_⟩ := hx d
  apply U.eventually_mono (U.eventually_and (hy.open_band hu hk hc hg hξ)
    (U.eventually_and (hF.missed h0 hp hB hU ht.value) (U.eventually_and h.anchored
      (U.eventually_and hy.names (h.exits m)))))
  rintro j ⟨⟨hj,hb⟩,hm,⟨C,hs,w,hp',hv,ha⟩,⟨hc',_⟩,hr⟩
  refine ⟨hj,w,ha.depart h0 hp hw hB ht.below hs hp' hv hF hm ?_ hb hy.bounds.2 hr⟩
  exact hc' ▸ h.value j

end InfinitaryCombinatorics.PCF

/-!
# A strict sequence of fixed laws inside any prescribed large set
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
structure EscapeLine (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (α : Point δ)
    (V : Point δ → Ideal (Point δ)) (g : Point δ → Point δ)
    (x : ℕ → Point δ) (a : ℕ → ℕ) : Prop where
  index : StrictMono x
  floors : StrictMono a
  advance : ∀ m, horizontalRow k 0 (g (x m)) < k (g (x (m+1)))
  step : ∀ m, FloorDeparture k B R i τ (a m) m α (a (m+1)) (V (x m)) (g (x m))

theorem ExactPanel.line (h : ExactPanel k μ B R i U τ V b)
    (hy : NamedProjection k μ i U τ b g α)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hx : AllSlabsLow k B R i τ)
    (hA : U.Eventually (· ∈ A)) (hξ : ν < k α) (d : ℕ) :
    ∃ x a, EscapeLine k B R i τ α V g x a ∧ a 0 = d ∧ ν < k (g (x 0)) ∧
      ∀ m, x m ∈ A ∩ (T ∩ Iio i) := by
  classical
  let State := ℕ × Iio (k α) × Iio i
  have aux (m : ℕ) (s : State) : ∃ t : State,
      t.2.2.val ∈ A ∩ (T ∩ Iio i) ∧ s.2.2.val < t.2.2.val ∧
      s.2.1.val < k (g t.2.2.val) ∧ t.2.1.val = horizontalRow k 0 (g t.2.2.val) ∧
      FloorDeparture k B R i τ s.1 m α t.1 (V t.2.2.val) (g t.2.2.val) := by
    have hz := U.eventually_and (U.eventually_and hA hU.sites)
      (U.eventually_and (hU.finalSeg _ s.2.2.property)
        (h.departures hy hu hk hc hg hw hB hU.ultra ht hx s.1 m s.2.1.property))
    by_contra hn
    apply hU.ultra.1.not_eventually_of_forall_not _ hz
    rintro j ⟨hj,hl,hh,w,hw'⟩
    exact hn ⟨⟨w,⟨_,hw'.bounds.1⟩,⟨j,hj.2.2⟩⟩,hj,hl,hh,rfl,hw'⟩
  choose shift hn using aux
  obtain ⟨j,hj⟩ := hU.strict_limit.1
  let s : ℕ → State := Nat.rec ⟨d,⟨ν,hξ⟩,⟨j,hj⟩⟩ shift
  let x (m : ℕ) := (s (m+1)).2.2.val
  let a (m : ℕ) := (s m).1
  have step (m) : FloorDeparture k B R i τ (a m) m α (a (m+1)) (V (x m)) (g (x m)) :=
    (hn m (s m)).2.2.2.2
  refine ⟨x,a,⟨strictMono_nat_of_lt_succ (fun m => (hn (m+1) (s (m+1))).2.1),
    strictMono_nat_of_lt_succ (fun m => (step m).grows),?_,step⟩,
    rfl,(hn 0 (s 0)).2.2.1,fun m => (hn m (s m)).1⟩
  intro m
  exact (hn m (s m)).2.2.2.1.symm.trans_lt (hn (m+1) (s (m+1))).2.2.1

end InfinitaryCombinatorics.PCF

/-!
# Uniformly growing width, witnessed by the same laws across all late heights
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
theorem EscapeLine.terminals (h : EscapeLine k B R i τ α V g x a) :
    StrictMono fun m => horizontalRow k 0 (g (x m)) :=
  strictMono_nat_of_lt_succ fun m => (h.advance m).trans (base_lt_horizontalRow k 0 _)

def LargeRow (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i α : Point δ) (V : Point δ → Ideal (Point δ))
    (x : ℕ → Point δ) (a : ℕ → ℕ) (m n : ℕ) (s : Point δ) : Prop :=
  omegaStep^[m] (k i) ≤ k s ∧ finStep (k s) (n+1) < k α ∧
  HasTrueCofinality (frame (pairedRow k (fun _ => n)) (V (x m))) (length (finStep (k s) (n+1))) ∧
  ¬ OnSupport (rowArray k) (addressSlab k B R i (a m)) (finStep (k s) (n+1))

theorem EscapeLine.separate (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (hm : w < m) (hn : a m ≤ n)
    (h₁ : LargeRow k B R i α V x a w n j) (h₂ : LargeRow k B R i α V x a m n l) :
    finStep (k j) (n+1) ≠ finStep (k l) (n+1) := by
  have hle := h.floors.monotone (Nat.succ_le_of_lt hm)
  have hs : (j,n+1) ∈ addressSlab k B R i (a m) :=
    ⟨n,hn,j,rfl,_,(h.step w).law.enlarge (terminalFloor_mono hle),h₁.2.2.1⟩
  intro he
  apply h₂.2.2.2
  rw [← he]
  exact subset_pcfClosure (rowArray_regular hk) _ hs

theorem EscapeLine.width (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (N : ℕ) :
    ∃ p, ∀ n ≥ p, ∃ t : Fin N → Point δ,
      (∀ m, LargeRow k B R i α V x a m.val n (t m)) ∧
      Function.Injective (fun m => finStep (k (t m)) (n+1)) := by
  choose f hf using fun m : Fin N => (h.step m.val).rows
  obtain ⟨r,hr⟩ := (finite_range fun m : Fin N => max (f m) (a m.val)).bddAbove
  refine ⟨r,fun n hn => ?_⟩
  have hh (m : Fin N) : f m ≤ n ∧ a m.val ≤ n :=
    max_le_iff.mp ((hr (mem_range_self m)).trans hn)
  have aux (m : Fin N) : ∃ s, LargeRow k B R i α V x a m.val n s := by
    obtain ⟨s,hl,he,hs,hout⟩ := hf m n (hh m).1
    exact ⟨s,hl,he.trans_lt (h.step m.val).bounds.1,hs,hout⟩
  choose t ht using aux
  refine ⟨t,ht,fun m r he => ?_⟩
  rcases lt_trichotomy m.val r.val with hl|hl|hl
  · exact (h.separate hk hl (hh r).2 (ht m) (ht r) he).elim
  · exact Fin.ext hl
  exact (h.separate hk hl (hh m).2 (ht r) (ht m) he.symm).elim

end InfinitaryCombinatorics.PCF

/-!
# No cofinal set of uniformly narrow pure spectra at the original cut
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
def ThinPureRows (k : Point δ → Cardinal.{u}) (R : Set (Point δ))
    (i : Point δ) (ν : Cardinal.{u}) : Prop :=
  ∃ M : ℕ, ∃ S : Set ℕ, IsCofinal S ∧ ∀ n ∈ S,
    ∃ t : Fin M → Cardinal.{u}, ∀ γ < ν,
      AtTail (pairedRow k (fun _ => n)) R i γ → γ ∈ range t

theorem EscapeLine.not_thin (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (hR : R ⊆ E) (hle : k α ≤ ν) :
    ¬ ThinPureRows k E i ν := by
  rintro ⟨L',S,hS,hf⟩
  obtain ⟨p,hp⟩ := h.width hk (L'+1)
  obtain ⟨n,hn,hn'⟩ := hS p
  obtain ⟨t,ht,hIn⟩ := hp n hn'
  obtain ⟨z,hz⟩ := hf n hn
  have aux (m : Fin (L'+1)) : ∃ j, z j = finStep (k (t m)) (n+1) := by
    exact hz _ ((ht m).2.1.trans_le hle)
      ⟨_,(h.step m.val).law.enlarge (fun _ hx => hR hx.1),(ht m).2.2.1⟩
  choose f hf' using aux
  have hi : Function.Injective f := fun m r he =>
    hIn ((hf' m).symm.trans ((congrArg z he).trans (hf' r)))
  simpa using Fintype.card_le_of_injective _ hi

def CoherentWidth (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R T : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw T i U → TerminalDefect k μ U τ →
    ∃ V b g α, ExactPanel k μ B R i U τ V b ∧ NamedProjection k μ i U τ b g α ∧
      ¬ ThinPureRows k R i (k α) ∧
      ∀ A : Set (Point δ), U.Eventually (· ∈ A) → ∀ ν < k α, ∀ d : ℕ,
        ∃ x a, EscapeLine k B R i τ α V g x a ∧ a 0 = d ∧ ν < k (g (x 0)) ∧
          ∀ m, x m ∈ A ∩ (T ∩ Iio i)

end InfinitaryCombinatorics.PCF

/-!
# A fixed-floor mixed obstruction or coherent escape with diverging true row width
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
theorem ReceiverData.wide_failure (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    (∃ d, FixedFloorEdge k μ B R d) ∨
      ∃ A ⊆ R, IsClub A ∧ EscapingFloors k μ B A ∧
        ∃ T ⊆ A, IsClub T ∧ CoherentWidth k μ B A T := by
  rcases persistentFloor_or_escape hd hu hR k μ B with ⟨d,hp⟩ | ⟨A,hA,ha,hn⟩
  · exact Or.inl ⟨d,hp.fixed h hd hu hk hc hg he hw hdm hRE hED⟩
  have hdm' : DominantTrace k μ B E A :=
    fun i U τ hU hv => hdm i U τ (hU.enlarge hA) hv
  obtain ⟨T,hT,ht,_,hy⟩ := h.exact_panels hd hu hk hc hg he hw hdm' (hA.trans hRE) hED ha
  refine Or.inr ⟨A,hA,ha,hn,T,hT,ht,fun i U τ hU hv => ?_⟩
  have hnone := hn _ _ _ (hU.enlarge hT) hv
  have hl := hdm'.low_slabs (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) h.system (hA.trans hRE)
    (hU.enlarge hT) hv hnone
  obtain ⟨V,b,hp,_⟩ := hy i U τ hU hv
  obtain ⟨g,α,hg'⟩ := hp.escape_names hu hk hc hg he hU.ultra hv hnone
  refine ⟨V,b,g,α,hp,hg',?_,fun _ hJ _ hξ d =>
    hp.line hg' hu hk hc hg hw h.system hU hv hl hJ hξ d⟩
  obtain ⟨x,a,hline,_⟩ := hp.line (A := univ) hg' hu hk hc hg hw h.system hU hv hl
    (U.eventually_of_forall (fun j => mem_univ j)) (hu.trans (hk α)) 0
  exact hline.not_thin (fun j => (hu.trans (hk j)).le) Subset.rfl le_rfl

end InfinitaryCombinatorics.PCF
